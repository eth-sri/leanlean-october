module

public import Mathlib

@[expose] public section

noncomputable section

namespace PottsDiscontinuity

open Real Filter Topology

/-!
# Partial-fraction series for `coth`, `tanh` and `1 / sinh`

All identities are derived from Mathlib's Mittag-Leffler expansion of the cotangent
(`cot_series_rep'`).  For `a > 0`:

* `π coth (π a) = 1 / a + ∑_{n ≥ 1} 2 a / (a² + n²)` (`pi_coth_eq`);
* `∑_{k ≥ 0} 1 / (a² + (2k+1)²) = (π / (4a)) tanh (π a / 2)` (`hasSum_inv_sq_add_odd_sq`);
* `∑_{n ≥ 0} (-1)^n / (a² + n²) = π / (2a sinh (π a)) + 1 / (2a²)` (`hasSum_alt_inv_sq_add_sq`).
-/

theorem summable_inv_sq_add_succ_sq (a : ℝ) :
    Summable (fun n : ℕ => 1 / (a ^ 2 + (n + 1) ^ 2)) := by
  have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h1
  · positivity
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg a]

/-- The `coth` series, from Mathlib's `cot_series_rep'` evaluated at `i a`. -/
theorem pi_coth_eq (a : ℝ) (ha : 0 < a) :
    π * (Real.cosh (π * a) / Real.sinh (π * a)) =
      1 / a + ∑' n : ℕ, 2 * a / (a ^ 2 + (n + 1) ^ 2) := by
  have hx : (a * Complex.I) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp at this
    exact ha.ne' this.symm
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
    field_simp
    simp
  have hterm : ∀ n : ℕ, (1 / (a * Complex.I - (n + 1)) +
      1 / (a * Complex.I + (n + 1))) =
      -(Complex.I * (2 * a / (a ^ 2 + (n + 1) ^ 2) : ℝ)) := by
    intro n
    have h1 : (a : ℂ) ^ 2 + (n + 1) ^ 2 ≠ 0 := by
      exact_mod_cast by positivity
    have h2 : a * Complex.I - (n + 1) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact ha.ne' this
    have h3 : a * Complex.I + (n + 1) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact ha.ne' this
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
  have h6 := h
  have h7 : (π * (Real.cosh (π * a) / Real.sinh (π * a))) =
      ((1 / a + ∑' n : ℕ, 2 * a / (a ^ 2 + (n + 1) ^ 2) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    push_cast at h6 ⊢
    linear_combination (-1) * h6
  exact_mod_cast h7

/-- The value `∑_{n ≥ 0} 1 / (a² + n²)`. -/
def invSqSumValue (a : ℝ) : ℝ :=
  π * (Real.cosh (π * a) / Real.sinh (π * a)) / (2 * a) + 1 / (2 * a ^ 2)

theorem hasSum_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / (a ^ 2 + n ^ 2)) (invSqSumValue a) := by
  have h0 := pi_coth_eq a ha
  have hsum : HasSum (fun n : ℕ => 2 * a * (1 / (a ^ 2 + (n + 1) ^ 2)))
      (π * (Real.cosh (π * a) / Real.sinh (π * a)) - 1 / a) := by
    have := ((summable_inv_sq_add_succ_sq a).mul_left (2 * a)).hasSum
    grind
  have hsum2 := hsum.div_const (2 * a)
  have hsum3 : HasSum (fun n : ℕ => 1 / (a ^ 2 + (n + 1 : ℕ) ^ 2))
      ((π * (Real.cosh (π * a) / Real.sinh (π * a)) - 1 / a) / (2 * a)) := by
    convert hsum2 using 1
    funext n
    push_cast
    field_simp
  apply (hasSum_nat_add_iff' 1).1
  convert hsum3 using 1
  simp [invSqSumValue, Finset.sum_range_one, Nat.cast_zero]
  ring

theorem two_coth_two_mul_sub_coth (x : ℝ) (hx : 0 < x) :
    2 * (Real.cosh (2 * x) / Real.sinh (2 * x)) - Real.cosh x / Real.sinh x =
      Real.sinh x / Real.cosh x := by
  grind [Real.sinh_two_mul, Real.cosh_two_mul]

theorem coth_sub_coth_two_mul (x : ℝ) (hx : 0 < x) :
    Real.cosh x / Real.sinh x - Real.cosh (2 * x) / Real.sinh (2 * x) =
      1 / Real.sinh (2 * x) := by
  rw [Real.sinh_two_mul, Real.cosh_two_mul]; field_simp; nlinarith [Real.cosh_sq x]

theorem hasSum_inv_sq_add_even {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => 1 / (a ^ 2 + (2 * k : ℕ) ^ 2)) (invSqSumValue (a / 2) / 4) := by
  convert (hasSum_inv_sq_add_sq (half_pos ha)).div_const 4 using 1
  funext k
  push_cast
  field_simp
  norm_num

theorem hasSum_inv_sq_add_odd {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => 1 / (a ^ 2 + (2 * k + 1 : ℕ) ^ 2))
      (invSqSumValue a - invSqSumValue (a / 2) / 4) := by
  have hf := hasSum_inv_sq_add_sq ha
  have hodd : Summable (fun k : ℕ => 1 / (a ^ 2 + (2 * k + 1 : ℕ) ^ 2)) :=
    hf.summable.comp_injective (fun x y h => by simp_all)
  have h2 := HasSum.even_add_odd (f := fun n : ℕ => 1 / (a ^ 2 + (n : ℝ) ^ 2))
    (hasSum_inv_sq_add_even ha) hodd.hasSum
  grind [hf.unique, hodd.hasSum]

/-- The `tanh` partial fractions: `∑_{k ≥ 0} 1 / (a² + (2k+1)²) = (π / (4a)) tanh (π a / 2)`. -/
theorem hasSum_inv_sq_add_odd_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => 1 / (a ^ 2 + (2 * k + 1) ^ 2))
      (π / (4 * a) * Real.tanh (π * a / 2)) := by
  have H := two_coth_two_mul_sub_coth (π * a / 2) (by positivity)
  rw [show 2 * (π * a / 2) = π * a by ring] at H
  rw [Real.tanh_eq_sinh_div_cosh, ← H]
  convert hasSum_inv_sq_add_odd ha using 1
  · simp
  · simp [invSqSumValue]
    ring

/-- The alternating series
`∑_{n ≥ 0} (-1)^n / (a² + n²) = π / (2a sinh (π a)) + 1 / (2a²)`. -/
theorem hasSum_alt_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => (-1) ^ n / (a ^ 2 + n ^ 2))
      (π / (2 * a * Real.sinh (π * a)) + 1 / (2 * a ^ 2)) := by
  convert HasSum.even_add_odd (f := fun n : ℕ => (-1) ^ n / (a ^ 2 + n ^ 2))
    (by
      convert hasSum_inv_sq_add_even ha using 1
      funext k
      simp [pow_mul])
    (by
      convert (hasSum_inv_sq_add_odd ha).neg using 1
      funext k
      simp [pow_succ, pow_mul]
      ring) using 1
  have hx : 0 < π * a / 2 := by positivity
  grind [invSqSumValue, coth_sub_coth_two_mul]

/-!
# The identity (4.4): convergence, positivity and the value of the alternating tanh series

For every `lam > 0`, the partial sums `∑_{k=1}^N (-1)^k / k * tanh (k lam)` converge to a limit
`S`, the series `∑_{k ≥ 0} 4 / ((2k+1) sinh (π² (2k+1) / (2 lam)))` has a sum `T`, and
`lam + 2 S = T > 0` (`identity44`).

The proof expands `tanh (m lam) / m = ∑_j c_j(m)` into partial fractions
(`hasSum_cTerm_tanh`), interchanges the (conditionally convergent) double series with Tannery's
theorem, using the alternating-series bound `|∑_{m ≤ N} (-1)^m c_j(m)| ≤ c_j(1)`
(`alt_partial_sum_bounds`), and evaluates the inner alternating series in closed form
(`hasSum_alt_cTerm`).
-/

/-! ### Alternating partial sums of an antitone nonnegative sequence -/

theorem alt_partial_sum_bounds : ∀ (N : ℕ) (u : ℕ → ℝ), Antitone u → (∀ i, 0 ≤ u i) →
    0 ≤ ∑ i ∈ Finset.range N, (-1) ^ i * u i ∧
      ∑ i ∈ Finset.range N, (-1) ^ i * u i ≤ u 0
  | 0, u, _, h0 => by simp [h0]
  | N + 1, u, hu, h0 => by
    have ih := alt_partial_sum_bounds N (fun i => u (i + 1))
      (fun a b hab => hu (by omega)) (fun i => h0 _)
    have h01 : u 1 ≤ u 0 := hu (by omega)
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range N, (-1) ^ (i + 1) * u (i + 1) =
        -∑ i ∈ Finset.range N, (-1) ^ i * u (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      ring
    rw [e]
    simp [pow_zero, one_mul]
    constructor <;> linarith [ih.1, ih.2]

theorem sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g k = ∑ n ∈ Finset.range N, g (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_Icc_succ_top, ih, Finset.sum_range_succ]

/-! ### The sum of the odd reciprocal squares -/

theorem hasSum_odd_inv_sq : HasSum (fun j : ℕ => 1 / (2 * (j : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have hev : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 6 / 4) := by
    have h := hasSum_zeta_two.div_const 4
    grind
  have hodd : Summable (fun j : ℕ => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.comp_injective (fun x y h => by simp_all)
  have h3 := hasSum_zeta_two.unique (HasSum.even_add_odd hev hodd.hasSum)
  have e : ∑' j : ℕ, 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  rw [← e]
  convert hodd.hasSum using 1
  simp

theorem hasSum_odd_inv_sq_mul (c : ℝ) :
    HasSum (fun j : ℕ => c / (2 * j + 1) ^ 2) (c * (π ^ 2 / 8)) := by
  convert hasSum_odd_inv_sq.mul_left c using 1
  grind

/-! ### The partial-fraction terms -/

/-- `c_j(m) = 8 lam / ((2j+1)² π² + 4 m² lam²)`, so that `tanh (m lam) / m = ∑_j c_j(m)`. -/
def cTerm (lam : ℝ) (j : ℕ) (m : ℝ) : ℝ :=
  8 * lam / ((2 * j + 1) ^ 2 * π ^ 2 + 4 * m ^ 2 * lam ^ 2)

/-- The closed form of the inner alternating series. -/
def dTerm (lam : ℝ) (j : ℕ) : ℝ :=
  2 / ((2 * j + 1) * Real.sinh (π ^ 2 * (2 * j + 1) / (2 * lam))) -
    4 * lam / ((2 * j + 1) ^ 2 * π ^ 2)

theorem cTerm_pos {lam : ℝ} (hlam : 0 < lam) (j : ℕ) (m : ℝ) : 0 < cTerm lam j m := by
  unfold cTerm
  positivity

theorem hasSum_cTerm_tanh {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm : 0 < m) :
    HasSum (fun j : ℕ => cTerm lam j m) (Real.tanh (m * lam) / m) := by
  have ha : 0 < 2 * m * lam / π := by positivity
  have h := (hasSum_inv_sq_add_odd_sq ha).mul_left (8 * lam / π ^ 2)
  convert h using 1
  · funext j
    unfold cTerm
    field_simp
    ring
  · grind

theorem hasSum_alt_cTerm {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    HasSum (fun n : ℕ => (-1) ^ (n + 1) * cTerm lam j (n + 1)) (dTerm lam j) := by
  set b : ℝ := (2 * j + 1) * π / (2 * lam) with hb
  have h := (hasSum_nat_add_iff' 1
    (g := π / (2 * b * Real.sinh (π * b)) + 1 / (2 * b ^ 2))).2 (hasSum_alt_inv_sq_add_sq (by positivity))
  convert h.mul_left (2 / lam) using 1
  · funext n
    unfold cTerm
    simp [hb]
    push_cast
    field_simp; ring
  · unfold dTerm
    simp [Finset.sum_range_one, Nat.cast_zero, pow_zero, zero_pow, add_zero,
      one_div]
    have e : π * b = π ^ 2 * (2 * j + 1) / (2 * lam) := by
      ring
    rw [e]
    simp [hb]
    field_simp
    ring

/-! ### Bounds -/

theorem cTerm_antitone {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    Antitone (fun n : ℕ => cTerm lam j (n + 1)) := by
  intro a b hab
  unfold cTerm
  have hab' : (a : ℝ) + 1 ≤ b + 1 := by exact_mod_cast Nat.succ_le_succ hab
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [sq_nonneg lam, mul_le_mul hab' hab' (by positivity) (by positivity)]

theorem cTerm_one_le {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    cTerm lam j ((0 : ℕ) + 1) ≤ 8 * lam / ((2 * j + 1) ^ 2 * π ^ 2) := by
  unfold cTerm
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [sq_nonneg lam]

/-- The partial sums of the inner alternating series are dominated by `c_j(1)`. -/
theorem norm_partial_cTerm_le {lam : ℝ} (hlam : 0 < lam) (j N : ℕ) :
    ‖∑ n ∈ Finset.range N, (-1) ^ (n + 1) * cTerm lam j (n + 1)‖ ≤
      8 * lam / ((2 * j + 1) ^ 2 * π ^ 2) := by
  have hb := alt_partial_sum_bounds N (fun n : ℕ => cTerm lam j (n + 1))
    (cTerm_antitone hlam j) (fun i => (cTerm_pos hlam j _).le)
  have e : ∑ n ∈ Finset.range N, (-1) ^ (n + 1) * cTerm lam j (n + 1) =
      -∑ n ∈ Finset.range N, (-1) ^ n * cTerm lam j (n + 1) := by
    rw [← Finset.sum_neg_distrib]
    ring
  rw [e, norm_neg, Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2.trans (cTerm_one_le hlam j)

theorem summable_bound {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun j : ℕ => 8 * lam / ((2 * j + 1) ^ 2 * π ^ 2)) lam := by
  have h := hasSum_odd_inv_sq_mul (8 * lam / π ^ 2)
  have hpi := Real.pi_ne_zero
  grind

/-! ### The terms `4 / ((2k+1) sinh (π² (2k+1) / (2 lam)))` -/

theorem tTerm_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < 4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam))) := by
  positivity

theorem tTerm_le {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam))) ≤
      8 * lam / ((2 * k + 1) ^ 2 * π ^ 2) := by
  have hy : 0 < π ^ 2 * (2 * k + 1) / (2 * lam) := by positivity
  have hk : 0 < 2 * (k : ℝ) + 1 := by positivity
  calc _
      ≤ 4 / ((2 * k + 1) * (π ^ 2 * (2 * k + 1) / (2 * lam))) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.2 hy.le) hk.le
    _ = _ := by
        field_simp
        norm_num

theorem summable_tTerm {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun k : ℕ =>
      4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam)))) :=
  Summable.of_nonneg_of_le (fun k => (tTerm_pos hlam k).le) (tTerm_le hlam)
    (summable_bound hlam).summable

theorem dTerm_eq {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    dTerm lam j =
      (4 / ((2 * j + 1) * Real.sinh (π ^ 2 * (2 * j + 1) / (2 * lam)))) / 2 -
        4 * lam / ((2 * j + 1) ^ 2 * π ^ 2) := by
  grind [dTerm]

/-! ### The main identity -/

/-- **Identity (4.4)** together with the convergence and positivity statements: for every
`lam > 0`, the partial sums of `∑ (-1)^k / k * tanh (k lam)` converge to `S`, the hyperbolic series
sums to `T`, and `lam + 2 S = T > 0`. -/
theorem identity44 (lam : ℝ) (hlam : 0 < lam) :
    ∃ S T : ℝ,
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
          (-1) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
      HasSum (fun k : ℕ => 4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam)))) T ∧
      0 < lam + 2 * S ∧ lam + 2 * S = T := by
  have hT := (summable_tTerm hlam).hasSum
  set T := ∑' k : ℕ, 4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam)))
    with hTdef
  have hTpos := (summable_tTerm hlam).tsum_pos (fun k => (tTerm_pos hlam k).le) 0
    (tTerm_pos hlam 0)
  have hd : HasSum (fun j : ℕ => dTerm lam j) (T / 2 - lam / 2) := by
    convert (hT.div_const 2).sub (hasSum_odd_inv_sq_mul (4 * lam / π ^ 2)) using 1
    · funext j
      rw [dTerm_eq hlam j]
      field_simp
    · field_simp
      ring
  set S := ∑' j : ℕ, dTerm lam j with hSdef
  have hS := hd.tsum_eq
  refine ⟨S, T, ?_, hT, by linarith, by grind⟩
  -- Tannery
  have hf : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (-1) ^ k / k * Real.tanh (k * lam) =
      ∑' j : ℕ, ∑ n ∈ Finset.range N, (-1) ^ (n + 1) * cTerm lam j (n + 1) := by
    intro N
    rw [Summable.tsum_finsetSum, sum_Icc_one_eq_sum_range]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [(hasSum_cTerm_tanh hlam (by positivity)).mul_left ((-1) ^ (n + 1)) |>.tsum_eq]
      push_cast
      ring
    · intro n _
      exact ((hasSum_cTerm_tanh hlam (by positivity)).mul_left ((-1) ^ (n + 1))).summable
  simp_rw [hf]
  exact tendsto_tsum_of_dominated_convergence (summable_bound hlam).summable
    (fun j => (hasSum_alt_cTerm hlam j).tendsto_sum_nat)
    (Eventually.of_forall fun N j => norm_partial_cTerm_le hlam j N)

end PottsDiscontinuity

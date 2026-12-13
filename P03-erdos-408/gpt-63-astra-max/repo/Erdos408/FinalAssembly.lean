module

public import Erdos408.CrossTerm
public import Erdos408.Cumulative
public import Erdos408.IntegerMoments
public import Erdos408.PrimeMoments
public import Erdos408.Renewal
public import Mathlib.Order.Interval.Set.Nat

/-!
# Assembly of Erdős Problem 408: distribution of iterated totient heights

Under `RectangleInput`, `dyadic_moments` gives the dyadic prime moments of `F`,
and `cumulative_moments` the cumulative ones. `first_renewal` produces
`1 / log 3 ≤ α ≤ 1 / log 2` with `B(x) = α L + O(L T⁻⁵)`. Then `cross_term`
and `second_renewal` give `C(x) + D(x) = α² L² + O(L² T⁻⁵)`. With the integer
moments,

  `∑_{n ≤ x} (F n - α L)² = ∑ F(n)² - 2 α L ∑ F n + α² L² ⌊x⌋ = O(x L² T⁻⁵)`.

Since `∑_{n ≤ x} log²(x / n) = O(x)` and `|f n - F n| ≤ 1`, the same bound
holds for `∑ (f n - α log n)²`. The exceptional counts and the two density
statements follow by Chebyshev's inequality on `(√x, x]`.
-/

@[expose] public section

namespace Erdos408
open Filter
open scoped Topology

/-- `log log x → ∞`. -/
theorem tendsto_log_log_atTop : Tendsto (fun x : ℝ => Real.log <| Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Under `RectangleInput` there is `1 / log 3 ≤ α ≤ 1 / log 2` with
`B(x) = α L + O(L T⁻⁵)` and `C(x) + D(x) = α² L² + O(L² T⁻⁵)`. -/
theorem harmonic_moments (hR : RectangleInput) :
    ∃ α K : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∀ᶠ x : ℝ in atTop,
      |harmonicF x - α * Real.log x| ≤ K * Real.log x / Real.log (Real.log x) ^ 5 ∧
        |harmonicFSq x + harmonicFPair x - α ^ 2 * Real.log x ^ 2| ≤
          K * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
  obtain ⟨K₀, h₀⟩ := dyadic_moments hR
  obtain ⟨K₁, h₁⟩ := cumulative_moments h₀
  obtain ⟨α, K₂, hα₃, hα₂, hB⟩ := first_renewal <| h₁.mono fun t ht => ht.1
  obtain ⟨K₃, hD⟩ := cross_term hB
  have hT := tendsto_log_log_atTop.eventually_ge_atTop 0
  -- one constant for the second cumulative moment and the cross term
  have h₁' : ∀ᶠ t : ℝ in atTop,
      |primeFSq t - (primesIoc 1 t).card * (harmonicFSq t + harmonicFPair t)| ≤
        max K₁ K₃ * t * Real.log t / Real.log (Real.log t) ^ 6 := by
    filter_upwards [h₁, eventually_ge_atTop 1] with t ht ht₁
    have : 0 ≤ t * Real.log t := mul_nonneg (by linarith) <| Real.log_nonneg ht₁
    refine ht.2.trans <| div_le_div_of_nonneg_right ?_ <| by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hD' : ∀ᶠ x : ℝ in atTop,
      |harmonicFPair x - α ^ 2 / 2 * Real.log x ^ 2| ≤
        max K₁ K₃ * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
    filter_upwards [hD, hT] with x hx hTx
    exact hx.trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) <| sq_nonneg _) <| pow_nonneg hTx 5
  obtain ⟨K₄, hC⟩ := second_renewal h₁' hD'
  refine ⟨α, max K₂ <| K₄ + max K₁ K₃, hα₃, hα₂, ?_⟩
  filter_upwards [hB, hC, hD', hT, eventually_ge_atTop 1] with x hBx hCx hDx hTx hx₁
  refine ⟨hBx.trans <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) <| Real.log_nonneg hx₁) <| pow_nonneg hTx 5, ?_⟩
  -- `C + D - α² L² = (C - α² L² / 2) + (D - α² L² / 2)`
  exact le_trans
    (le_of_eq_of_le (by ring_nf) <| abs_add_le _ _ |>.trans <| add_le_add hCx hDx)
    <| le_of_eq_of_le (by ring) <| div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) <| sq_nonneg _) <| pow_nonneg hTx 5

/-- The variance of `F` about `α L`: `∑_{n ≤ x} (F n - α L)² = O(x L² T⁻⁵ + x L)`. -/
theorem variance_F (hR : RectangleInput) :
    ∃ α K : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∀ᶠ x : ℝ in atTop,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((F n : ℝ) - α * Real.log x) ^ 2 ≤
        K * (x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 + x * Real.log x) := by
  obtain ⟨α, K, hα₃, hα₂, hBC⟩ := harmonic_moments hR
  obtain ⟨K₁, hK₁⟩ := integer_first_moment
  obtain ⟨K₂, hK₂⟩ := integer_second_moment
  refine ⟨α, 5 * |K| + |K₂| + 4 * |K₁|, hα₃, hα₂, ?_⟩
  filter_upwards [hBC, tendsto_log_log_atTop.eventually_ge_atTop 0, eventually_ge_atTop 2]
    with x ⟨hB, hCD⟩ hT hx
  set L := Real.log x
  set T := Real.log L
  set N := ⌊x⌋₊
  have hL : 0 ≤ L := Real.log_nonneg <| by linarith
  have hT5 := pow_nonneg hT 5
  -- `0 ≤ α ≤ 2`, since `log 3 > 0` and `log 2 > 1 / 2`
  have hα₀ := le_trans (by positivity) hα₃
  have hα : α ≤ 2 := by
    refine hα₂.trans ?_
    rw [div_le_iff₀ <| Real.log_pos one_lt_two]
    linarith [Real.log_two_gt_d9]
  have hN₁ : (N : ℝ) ≤ x := Nat.floor_le <| by linarith
  have hid : ∑ n ∈ Finset.Icc 1 N, ((F n : ℝ) - α * L) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, (F n : ℝ) ^ 2 - 2 * (α * L) * ∑ n ∈ Finset.Icc 1 N, (F n : ℝ) +
        (α * L) ^ 2 * N := by
    rw [Finset.sum_congr rfl fun n _ => show ((F n : ℝ) - α * L) ^ 2 =
        (F n : ℝ) ^ 2 - 2 * (α * L) * F n + (α * L) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    ring
  rw [hid]
  set S₁ := ∑ n ∈ Finset.Icc 1 N, (F n : ℝ)
  set S₂ := ∑ n ∈ Finset.Icc 1 N, (F n : ℝ) ^ 2
  set δ₁ := harmonicF x - α * L
  set δ₂ := harmonicFSq x + harmonicFPair x - α ^ 2 * L ^ 2
  have he₁ := hK₁ x hx
  have he₂ := hK₂ x hx
  replace he₁ := abs_le.mp he₁
  replace he₂ := abs_le.mp he₂
  have hδ₁ := abs_le.mp hB
  have hδ₂ := abs_le.mp hCD
  -- `S₂ - 2 α L S₁ + α² L² N = x δ₂ - 2 α L x δ₁ + e₂ - 2 α L e₁ - α² L² (x - N)`
  have hexp : S₂ - 2 * (α * L) * S₁ + (α * L) ^ 2 * N =
      x * δ₂ - 2 * α * L * x * δ₁ + (S₂ - x * (harmonicFSq x + harmonicFPair x)) -
        2 * α * L * (S₁ - x * harmonicF x) - (α * L) ^ 2 * (x - N) := by
    ring
  rw [hexp]
  have hx₀ : 0 ≤ x := by linarith
  have h₁ : x * δ₂ ≤ |K| * (x * L ^ 2 / T ^ 5) := by
    have : δ₂ ≤ |K| * (L ^ 2 / T ^ 5) := by
      refine hδ₂.2.trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) <| div_nonneg (sq_nonneg _) hT5
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left this hx₀) <| by ring
  have h₂ : -(2 * α * L * x * δ₁) ≤ 4 * |K| * (x * L ^ 2 / T ^ 5) := by
    have : -δ₁ ≤ |K| * (L / T ^ 5) := by
      have := hδ₁.1
      have : K * L / T ^ 5 ≤ |K| * (L / T ^ 5) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self K) <| div_nonneg hL hT5
      linarith
    have h2αLx : 0 ≤ 2 * α * L * x := by positivity
    calc _ = _ := by ring
      _ ≤ 2 * 2 * L * x * (|K| * (L / T ^ 5)) :=
        le_trans (mul_le_mul_of_nonneg_left this h2αLx) <| by
          refine mul_le_mul_of_nonneg_right ?_ <| mul_nonneg (abs_nonneg _) <| div_nonneg hL hT5
          nlinarith [mul_le_mul_of_nonneg_right hα (mul_nonneg hL hx₀)]
      _ = _ := by ring
  have h₃ : S₂ - x * (harmonicFSq x + harmonicFPair x) ≤ |K₂| * (x * L) := by
    refine he₂.2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) <| mul_nonneg hx₀ hL
  have h₄ : -(2 * α * L * (S₁ - x * harmonicF x)) ≤ 4 * |K₁| * (x * L) := by
    have : -(S₁ - x * harmonicF x) ≤ |K₁| * x := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self K₁) hx₀]
    calc _ = 2 * α * L * -(S₁ - x * harmonicF x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this <| by positivity
      _ ≤ 2 * 2 * L * (|K₁| * x) := by
          refine mul_le_mul_of_nonneg_right ?_ <| mul_nonneg (abs_nonneg _) hx₀
          nlinarith
      _ = _ := by ring
  have h₅ : 0 ≤ (α * L) ^ 2 * (x - N) := mul_nonneg (sq_nonneg _) <| by linarith
  have ha : 0 ≤ x * L ^ 2 / T ^ 5 := div_nonneg (mul_nonneg hx₀ <| sq_nonneg _) hT5
  nlinarith [mul_nonneg (abs_nonneg K) (mul_nonneg hx₀ hL), mul_nonneg (abs_nonneg K₂) ha,
    mul_nonneg (abs_nonneg K₁) ha]

/-- `u² ≤ 16 exp (u / 2)` for `u ≥ 0`, since `u / 4 < exp (u / 4)`. -/
theorem sq_le_exp_half {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ 16 * Real.exp (u / 2) := by
  have h := Real.add_one_le_exp <| u / 4
  have he : Real.exp (u / 2) = Real.exp (u / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  nlinarith

/-- `∑_{n ≤ N} 1 / √n ≤ 2 √N`, since `1 / √(n + 1) ≤ 2 √(n + 1) - 2 √n`. -/
theorem sum_inv_sqrt_le (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, 1 / √(n : ℝ) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top <| by omega]
    push_cast
    have ha := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hb := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N + 1)
    have : 1 / √((N : ℝ) + 1) ≤ 2 * √((N : ℝ) + 1) - 2 * √(N : ℝ) := by
      rw [div_le_iff₀ <| Real.sqrt_pos.mpr <| by positivity]
      nlinarith [sq_nonneg (√(N : ℝ) - √((N : ℝ) + 1))]
    linarith

/-- `∑_{n ≤ x} log² (x / n) ≤ 32 x`. -/
theorem sum_log_div_sq_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (x / n) ^ 2 ≤ 32 * x := by
  calc _
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 16 * √x * (1 / √(n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
        have hnx := Nat.le_floor_iff hx |>.mp hn.2
        have hpos : 0 < x / n := div_pos (by linarith) <| by linarith
        have h := sq_le_exp_half <| Real.log_nonneg <| one_le_div (by linarith) |>.mpr hnx
        rw [Real.exp_half, Real.exp_log hpos, Real.sqrt_div' _ <| by linarith] at h
        exact h.trans_eq <| by ring
    _ = 16 * √x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / √(n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 16 * √x * (2 * √x) := by
        gcongr
        exact sum_inv_sqrt_le _ |>.trans
          <| mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| Nat.floor_le hx) <| by norm_num
    _ = _ := by
        grind

/-- The variance of `f` about `α log n`: `∑_{n ≤ x} (f n - α log n)² = O(x L² T⁻⁵)`. -/
theorem variance_f (hR : RectangleInput) :
    ∃ α : ℝ, 1 / Real.log 3 ≤ α ∧ α ≤ 1 / Real.log 2 ∧ ∃ K : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) - α * Real.log n) ^ 2 ≤
        K * x * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
  obtain ⟨α, K, hα₃, hα₂, hV⟩ := variance_F hR
  refine ⟨α, hα₃, hα₂, 8 * |K| + 514, ?_⟩
  -- `T⁵ ≤ L`, so `x L ≤ x L² T⁻⁵`
  have hTL : ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ^ 5 ≤ Real.log x := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
      one_pos, Real.tendsto_log_atTop.eventually_ge_atTop 0] with x hx hL
    simp only [Real.norm_eq_abs, Function.comp_apply, id_eq, one_mul, abs_of_nonneg hL] at hx
    exact le_abs_self _ |>.trans hx
  filter_upwards [hV, hTL, tendsto_log_log_atTop.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with x hVx hTLx hT hL hx
  set L := Real.log x
  set T := Real.log L
  set N := ⌊x⌋₊
  have hx₀ : 0 ≤ x := by linarith
  have hT5 := pow_pos hT 5
  have hα₀ := le_trans (by positivity) hα₃
  have hα : α ≤ 2 := by
    refine hα₂.trans ?_
    rw [div_le_iff₀ <| Real.log_pos one_lt_two]
    linarith [Real.log_two_gt_d9]
  -- `(f n - α log n)² ≤ 4 (F n - α L)² + 16 log² (x / n) + 2`
  have hpt : ∀ n ∈ Finset.Icc 1 N, ((f n : ℝ) - α * Real.log n) ^ 2 ≤
      4 * ((F n : ℝ) - α * L) ^ 2 + 16 * Real.log (x / n) ^ 2 + 2 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hfF := abs_le.mp <| abs_f_sub_F_le_one hn.1
    rw [show Real.log n = L - Real.log (x / n) by
      rw [Real.log_div (by linarith) <| by linarith]
      ring]
    have hα2 : α ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg ((f n : ℝ) - F n - ((F n : ℝ) - α * (L - Real.log (x / n)))),
      sq_nonneg ((F n : ℝ) - α * L - α * Real.log (x / n)),
      mul_le_mul_of_nonneg_right hα2 (sq_nonneg <| Real.log <| x / n)]
  have hN := Nat.floor_le hx₀
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at hsum
  have hlog := sum_log_div_sq_le hx₀
  have hb : x * L ≤ x * L ^ 2 / T ^ 5 := by
    rw [le_div_iff₀ hT5]
    nlinarith [mul_le_mul_of_nonneg_left hTLx (mul_nonneg hx₀ (by linarith : (0 : ℝ) ≤ L))]
  have hxL := le_mul_of_one_le_right hx₀ hL
  have hK : K * (x * L ^ 2 / T ^ 5 + x * L) ≤ |K| * (2 * (x * L ^ 2 / T ^ 5)) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity) |>.trans
      <| mul_le_mul_of_nonneg_left (by linarith) <| abs_nonneg K
  grind

/-- Chebyshev's inequality: if `c ≤ g` on `t ⊆ s` and `g ≥ 0` on `s`, then
`#t ≤ ∑_{n ∈ s} g n / c`. -/
theorem card_le_sum_div {s t : Finset ℕ} {g : ℕ → ℝ} {c : ℝ} (hts : t ⊆ s)
    (hg : ∀ n ∈ s, 0 ≤ g n) (hc : 0 < c) (ht : ∀ n ∈ t, c ≤ g n) :
    (t.card : ℝ) ≤ (∑ n ∈ s, g n) / c := by
  rw [le_div_iff₀ hc]
  exact le_of_eq_of_le (by simp) <| le_trans (Finset.sum_le_sum ht) <| Finset.sum_le_sum_of_subset_of_nonneg hts fun n hn _ => hg n hn

end Erdos408
